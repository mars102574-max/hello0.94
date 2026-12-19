import Direct300.Schedule

namespace Direct300.S4398

def slice : Slice := ⟨15591328034, 15594710078, 51197263821, 51208907771, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 211378 := by decide +kernel

def plan : Schedule 15591328034 15594710078 51197263821 51208907771 :=
  .leaf slice bounds.1

end Direct300.S4398
