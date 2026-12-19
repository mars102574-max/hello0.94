import Direct300.Schedule

namespace Direct300.S8205

def slice : Slice := ⟨28275106909, 28278398387, 95525779207, 95537423157, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205718 := by decide +kernel

def plan : Schedule 28275106909 28278398387 95525779207 95537423157 :=
  .leaf slice bounds.1

end Direct300.S8205
