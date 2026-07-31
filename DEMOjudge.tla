---------------------------- MODULE DEMOjudge -----------------------------
EXTENDS Naturals, Sequences, FiniteSets

(*************************************************************************)
(* DEMOjudge is a small online judge: it compiles a submission, runs     *)
(* it against test cases, and gives it a verdict.                        *)
(*                                                                       *)
(* This models its core, where delivery is at-least-once, judges         *)
(* crash, and a submission that runs out of retries escalates to a       *)
(* referee.                                                              *)
(*************************************************************************)

---------------------------------------------------------------------------
\* Constants

CONSTANTS Sub, Judge, MaxAttempts, MaxResolves, Verdict

\* No test case can report a compilation failure.
CaseVerdict == Verdict \ {"CE"}

Severity(v) ==
    CASE v = "AC"  -> 0
      [] v = "WA"  -> 1
      [] v = "TLE" -> 2
      [] v = "MLE" -> 3
      [] v = "RE"  -> 4
      [] v = "CE"  -> 5

Worse(a, b) == IF Severity(a) >= Severity(b) THEN a ELSE b

\* Without "CE" and "AC" no compilation could fail and no lease could open.
ASSUME MaxAttempts \in Nat \ {0}
ASSUME MaxResolves \in Nat
ASSUME "CE" \in Verdict /\ CaseVerdict # {}
ASSUME \A v \in Verdict : Severity(v) \in 0..5
ASSUME "AC" \in CaseVerdict

\* A model-only ceiling; DEMOjudge has none.
\* MaxResolves = 0 disables ResolveOrdered.
MaxAllowance == MaxAttempts * (1 + MaxResolves)

LeasePhase == {"compiling", "running", "ce"}

NoLease == [sub |-> "none", attempt |-> 0, phase |-> "compiling", worst |-> "AC"]

---------------------------------------------------------------------------
\* Variables

VARIABLES
    received,
    queued,
    leased,
    lease,
    attempts,
    allowances,
    judgments,
    escalated

vars == <<received, queued, leased, lease, attempts, allowances, judgments, escalated>>

Judgment == [sub: Sub, attempt: 1..MaxAllowance, verdict: Verdict]

TypeOK ==
    /\ received \subseteq Sub
    /\ queued \subseteq received
    /\ leased \subseteq received
    /\ lease \in [Judge ->
           [sub: Sub, attempt: 1..MaxAllowance, phase: LeasePhase, worst: Verdict]
           \cup {NoLease}]
    /\ attempts \in [Sub -> 0..MaxAllowance]
    /\ allowances \in [Sub -> MaxAttempts..MaxAllowance]
    /\ judgments \in Seq(Judgment)
    /\ escalated \subseteq received

Init ==
    /\ received = {}
    /\ queued = {}
    /\ leased = {}
    /\ lease = [j \in Judge |-> NoLease]
    /\ attempts = [s \in Sub |-> 0]
    /\ allowances = [s \in Sub |-> MaxAttempts]
    /\ judgments = <<>>
    /\ escalated = {}

---------------------------------------------------------------------------
\* Actions

HasVerdict(s) == \E i \in 1..Len(judgments) : judgments[i].sub = s

SubmissionReceived(s) ==
    /\ s \notin received
    /\ received' = received \cup {s}
    /\ queued' = queued \cup {s}
    /\ UNCHANGED <<leased, lease, attempts, allowances, judgments, escalated>>

\* received is UNCHANGED on purpose: a rejudge is not a second receipt.
RejudgeOrdered(s) ==
    /\ s \in received
    /\ s \notin queued
    /\ s \notin escalated
    /\ HasVerdict(s)
    /\ queued' = queued \cup {s}
    /\ UNCHANGED <<received, leased, lease, attempts, allowances, judgments, escalated>>

\* worst is per lease, not per submission, so a rejudge can improve a verdict.
Lease(j, s) ==
    /\ lease[j] = NoLease
    /\ s \in queued
    /\ s \notin leased
    /\ attempts[s] < allowances[s]
    /\ leased' = leased \cup {s}
    /\ attempts' = [attempts EXCEPT ![s] = @ + 1]
    /\ lease' = [lease EXCEPT ![j] =
                    [sub |-> s, attempt |-> attempts[s] + 1, phase |-> "compiling", worst |-> "AC"]]
    /\ UNCHANGED <<received, queued, allowances, judgments, escalated>>

\* No case id in the state: Worse is a max, so repeats collapse.
TestCaseJudged(j, v) ==
    /\ lease[j] # NoLease
    /\ lease[j].phase \in {"compiling", "running"}
    /\ v \in CaseVerdict
    /\ lease' = [lease EXCEPT ![j].phase = "running", ![j].worst = Worse(@, v)]
    /\ UNCHANGED <<received, queued, leased, attempts, allowances, judgments, escalated>>

CompilationFailed(j) ==
    /\ lease[j] # NoLease
    /\ lease[j].phase = "compiling"
    /\ lease' = [lease EXCEPT ![j].phase = "ce", ![j].worst = Worse(@, "CE")]
    /\ UNCHANGED <<received, queued, leased, attempts, allowances, judgments, escalated>>

\* The verdict is not a choice: it is the worst-of the cases this lease saw.
JudgmentCompleted(j, v) ==
    /\ lease[j] # NoLease
    /\ lease[j].phase # "compiling"
    /\ v = lease[j].worst
    /\ queued' = queued \ {lease[j].sub}
    /\ leased' = leased \ {lease[j].sub}
    /\ judgments' = Append(judgments, [sub |-> lease[j].sub, attempt |-> lease[j].attempt, verdict |-> v])
    /\ lease' = [lease EXCEPT ![j] = NoLease]
    /\ UNCHANGED <<received, attempts, allowances, escalated>>

\* The queue is untouched: durability lives outside the runtime.
Crash(j) ==
    /\ lease[j] # NoLease
    /\ lease' = [lease EXCEPT ![j] = NoLease]
    /\ UNCHANGED <<received, queued, leased, attempts, allowances, judgments, escalated>>

\* Enabled even while the leaseholder is alive. That is at-least-once.
Redeliver(s) ==
    /\ s \in leased
    /\ leased' = leased \ {s}
    /\ UNCHANGED <<received, queued, lease, attempts, allowances, judgments, escalated>>

\* The lease' conjunct is what makes the escape terminal:
\* without it a live lease goes on judging an escalated submission.
SubmissionEscalated(s) ==
    /\ s \in queued
    /\ s \notin leased
    /\ attempts[s] = allowances[s]
    /\ queued' = queued \ {s}
    /\ escalated' = escalated \cup {s}
    /\ lease' = [j \in Judge |-> IF lease[j].sub = s THEN NoLease ELSE lease[j]]
    /\ UNCHANGED <<received, leased, attempts, allowances, judgments>>

\* The budget is topped up, never rewound, so AttemptMonotone survives.
ResolveOrdered(s) ==
    /\ s \in escalated
    /\ allowances[s] + MaxAttempts <= MaxAllowance
    /\ escalated' = escalated \ {s}
    /\ queued' = queued \cup {s}
    /\ allowances' = [allowances EXCEPT ![s] = @ + MaxAttempts]
    /\ UNCHANGED <<received, leased, lease, attempts, judgments>>

Next ==
    \/ \E s \in Sub : SubmissionReceived(s)
    \/ \E s \in Sub : RejudgeOrdered(s)
    \/ \E j \in Judge, s \in Sub : Lease(j, s)
    \/ \E j \in Judge, v \in CaseVerdict : TestCaseJudged(j, v)
    \/ \E j \in Judge : CompilationFailed(j)
    \/ \E j \in Judge, v \in Verdict : JudgmentCompleted(j, v)
    \/ \E j \in Judge : Crash(j)
    \/ \E s \in Sub : Redeliver(s)
    \/ \E s \in Sub : SubmissionEscalated(s)
    \/ \E s \in Sub : ResolveOrdered(s)

---------------------------------------------------------------------------
\* Specification

\* Crash is a fault, and the ordered actions are outcomes, not obligations.
\* WF is per instance: WF on the existential would let one instance starve.
Fairness ==
    /\ \A j \in Judge, s \in Sub : WF_vars(Lease(j, s))
    /\ \A j \in Judge : WF_vars(\E v \in CaseVerdict : TestCaseJudged(j, v))
    /\ \A j \in Judge : WF_vars(\E v \in Verdict : JudgmentCompleted(j, v))
    /\ \A s \in Sub : WF_vars(Redeliver(s))
    /\ \A s \in Sub : WF_vars(SubmissionEscalated(s))

Spec == Init /\ [][Next]_vars /\ Fairness

---------------------------------------------------------------------------
\* Projection

\* Verdicts is what the outside world reads off the log.
\* FoldLeft and Reverse are defined here, not SequencesExt's.
EmptyVerdicts == [x \in {} |-> x]

RECURSIVE FoldLeft(_, _)
FoldLeft(log, acc) ==
    IF log = <<>>
    THEN acc
    ELSE LET e == Head(log)
             keep == e.sub \in DOMAIN acc /\ acc[e.sub].attempt >= e.attempt
             acc2 == IF keep
                     THEN acc
                     ELSE [x \in (DOMAIN acc) \cup {e.sub} |->
                             IF x = e.sub THEN e ELSE acc[x]]
         IN FoldLeft(Tail(log), acc2)

Verdicts(log) == FoldLeft(log, EmptyVerdicts)

RECURSIVE Reverse(_)
Reverse(log) ==
    IF log = <<>> THEN <<>> ELSE Reverse(Tail(log)) \o <<Head(log)>>

---------------------------------------------------------------------------
\* Invariants

Terminal(s) == HasVerdict(s) \/ s \in escalated

NoLoss == \A s \in received : s \in queued \/ Terminal(s)

\* A lease hides a message, it does not remove it.
LeasedInQueued == leased \subseteq queued

EscalatedStaysOut == \A s \in escalated : s \notin queued

\* No judge can append to an escalated submission.
EscalatedNotLeased ==
    \A j \in Judge : lease[j] # NoLease => lease[j].sub \notin escalated

CompileFailIffCE ==
    \A j \in Judge :
        lease[j] # NoLease =>
            (lease[j].phase = "ce" <=> lease[j].worst = "CE")

---------------------------------------------------------------------------
\* Action properties

AppendOnly ==
    [][ /\ Len(judgments') >= Len(judgments)
        /\ \A i \in 1..Len(judgments) : judgments'[i] = judgments[i] ]_vars

AttemptMonotone ==
    [][ \A s \in Sub : attempts'[s] >= attempts[s] ]_vars

ReceivedOnlyGrows ==
    [][ received \subseteq received' ]_vars

NoPhantomAttempt ==
    \A i \in 1..Len(judgments) : judgments[i].attempt <= attempts[judgments[i].sub]

UniqueJudgments ==
    \A i, j \in 1..Len(judgments) :
        (/\ judgments[i].sub = judgments[j].sub
         /\ judgments[i].attempt = judgments[j].attempt) => i = j

---------------------------------------------------------------------------
\* Temporal property

Progress == \A s \in Sub : (s \in received) ~> Terminal(s)

---------------------------------------------------------------------------
\* Invariants on the projection

FoldWellDefined ==
    /\ DOMAIN Verdicts(judgments) = {s \in received : HasVerdict(s)}
    /\ \A s \in DOMAIN Verdicts(judgments) :
          Cardinality({i \in 1..Len(judgments) :
                          /\ judgments[i].sub = s
                          /\ judgments[i].attempt = Verdicts(judgments)[s].attempt}) = 1

FoldIdempotent == Verdicts(judgments \o judgments) = Verdicts(judgments)

FoldOrderInsensitive == Verdicts(Reverse(judgments)) = Verdicts(judgments)

\* Stronger than the reversal probe: this reading cannot depend on order.
RecordedFor(s) == {judgments[i] : i \in {k \in 1..Len(judgments) : judgments[k].sub = s}}

VerdictsSet ==
    [s \in {judgments[i].sub : i \in 1..Len(judgments)} |->
        CHOOSE e \in RecordedFor(s) : \A f \in RecordedFor(s) : e.attempt >= f.attempt]

FoldMatchesSet == Verdicts(judgments) = VerdictsSet

===========================================================================
