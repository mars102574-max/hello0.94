import Direct300.Schedule

namespace Direct300.S8987

def slice : Slice := ⟨30843951620, 30847230272, 104631347644, 104642991594, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204916 := by decide +kernel

def plan : Schedule 30843951620 30847230272 104631347644 104642991594 :=
  .leaf slice bounds.1

end Direct300.S8987
