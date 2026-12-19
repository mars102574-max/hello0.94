import Direct300.Schedule

namespace Direct300.S6767

def slice : Slice := ⟨23522881603, 23526200554, 78781779965, 78793423911, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 207435 := by decide +kernel

def plan : Schedule 23522881603 23526200554 78781779965 78793423911 :=
  .leaf slice bounds.1

end Direct300.S6767
