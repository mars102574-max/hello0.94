import Direct300.Schedule

namespace Direct300.S6929

def slice : Slice := ⟨24060277137, 24063592692, 80668099767, 80679743717, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207223 := by decide +kernel

def plan : Schedule 24060277137 24063592692 80668099767 80679743717 :=
  .leaf slice bounds.1

end Direct300.S6929
