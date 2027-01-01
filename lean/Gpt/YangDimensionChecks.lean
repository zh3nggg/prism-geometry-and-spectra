import Gpt.YangDimensionRate

/-!
Integer predicates for primal and dual certificates.
Only the list length determines the recursion.
-/
noncomputable section
namespace FlatContainers.Yang
open Filter Topology Finset

variable {a b r : ℕ → ℝ} {c x : ℝ} {m n : ℕ}

namespace Arithmetic

open Energy Certificate

variable {d i p A U z S T C D H t : ℕ} {l : List ℕ}

def primal (d T i p A U : ℕ) : List ℕ → Bool
  | [] => decide (T ≤ A)
  | z :: l =>
    decide (p ≤ z) &&
    decide (d*i*z*z + (d+4)*U ≤ (2*d+4)*A*z) &&
    primal d T (i+1) z (A+z) (U+z*z) l

def dual (d H i C D : ℕ) : List ℕ → Bool
  | [] => decide (i = 0) && decide (C ≤ H + D)
  | t :: l =>
    let w := d*i*t + D - C
    let L := C + (d+2)*t
    decide (0 < i) && decide (0 < w) &&
    dual d H (i-1) (C + L*L/w + 1) (D + (d+4)*t) l

end Arithmetic

end FlatContainers.Yang
end
