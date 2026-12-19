import Direct300.Schedule

namespace Direct300.S2884

def slice : Slice := ⟨10425591880, 10429038342, 33566748166, 33578393176, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215404 := by decide +kernel

def plan : Schedule 10425591880 10429038342 33566748166 33578393176 :=
  .leaf slice bounds.1

end Direct300.S2884
