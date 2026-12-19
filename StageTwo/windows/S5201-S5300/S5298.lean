import Direct300.Schedule

namespace Direct300.S5298

def slice : Slice := ⟨18622368679, 18625723178, 61676818285, 61688462235, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209657 := by decide +kernel

def plan : Schedule 18622368679 18625723178 61676818285 61688462235 :=
  .leaf slice bounds.1

end Direct300.S5298
