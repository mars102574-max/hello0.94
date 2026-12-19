import Direct300.Schedule

namespace Direct300.S6437

def slice : Slice := ⟨22426446330, 22429772484, 74939276657, 74950920608, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207885 := by decide +kernel

def plan : Schedule 22426446330 22429772484 74939276657 74950920608 :=
  .leaf slice bounds.1

end Direct300.S6437
