import Direct300.Schedule

namespace Direct300.S5757

def slice : Slice := ⟨20159259038, 20162601386, 67021391062, 67033035014, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 208897 := by decide +kernel

def plan : Schedule 20159259038 20162601386 67021391062 67033035014 :=
  .leaf slice bounds.1

end Direct300.S5757
