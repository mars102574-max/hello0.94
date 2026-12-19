import Direct300.Schedule

namespace Direct300.S6768

def slice : Slice := ⟨23526200554, 23529519485, 78793423911, 78805067862, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207434 := by decide +kernel

def plan : Schedule 23526200554 23529519485 78793423911 78805067862 :=
  .leaf slice bounds.1

end Direct300.S6768
