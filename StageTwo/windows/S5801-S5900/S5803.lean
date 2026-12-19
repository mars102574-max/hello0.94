import Direct300.Schedule

namespace Direct300.S5803

def slice : Slice := ⟨20312980887, 20316322075, 67557012735, 67568656684, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208825 := by decide +kernel

def plan : Schedule 20312980887 20316322075 67557012735 67568656684 :=
  .leaf slice bounds.1

end Direct300.S5803
