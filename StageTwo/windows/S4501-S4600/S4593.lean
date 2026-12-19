import Direct300.Schedule

namespace Direct300.S4593

def slice : Slice := ⟨16250195235, 16253570821, 53467833955, 53479477905, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210975 := by decide +kernel

def plan : Schedule 16250195235 16253570821 53467833955 53479477905 :=
  .leaf slice bounds.1

end Direct300.S4593
