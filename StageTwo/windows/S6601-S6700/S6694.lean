import Direct300.Schedule

namespace Direct300.S6694

def slice : Slice := ⟨23280540518, 23283861030, 77931771656, 77943415607, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207532 := by decide +kernel

def plan : Schedule 23280540518 23283861030 77931771656 77943415607 :=
  .leaf slice bounds.1

end Direct300.S6694
