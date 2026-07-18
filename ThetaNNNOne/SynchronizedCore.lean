import ThetaNNNOne.SecondCrossAll

/-!
# Packaging the synchronized core

The first and second synchronized cross families are now global theorems.
This file isolates the remaining log-concavity obligations for the general
`n >= 6` synchronized-core theorem.
-/

namespace ThetaNNNOne

/--
Once the two core log-concavity statements are available, the synchronized
core follows from the already verified support, first-cross, and second-cross
layers.
-/
theorem synchronized_core_of_logConcavity {n : Nat} (hn : 2 <= n)
    (hU : LogConcave (U n)) (hV : LogConcave (V n)) :
    Synchronized (U n) (V n) := by
  exact And.intro hU
    (And.intro hV
      (And.intro (U_noInternalZeros hn)
        (And.intro (V_noInternalZeros hn)
          (And.intro (firstSyncCross_all n) (secondSyncCross_all n)))))

/-- The synchronized core is already complete for all parameters `n <= 5`. -/
theorem synchronized_core_small_parameters {n : Nat} (hn : n <= 5) :
    Synchronized (U n) (V n) := by
  interval_cases n
  · exact synchronized_zero_parameter
  · exact synchronized_one_parameter
  · exact synchronized_two_parameter
  · exact synchronized_three_parameter
  · exact synchronized_four_parameter
  · exact synchronized_five_parameter

/--
For `n >= 6`, the global synchronized-core theorem has been reduced exactly to
the two log-concavity statements.
-/
theorem synchronized_core_large_of_logConcavity {n : Nat} (hn : 6 <= n)
    (hU : LogConcave (U n)) (hV : LogConcave (V n)) :
    Synchronized (U n) (V n) := by
  exact synchronized_core_of_logConcavity (n := n) (by omega) hU hV

end ThetaNNNOne
