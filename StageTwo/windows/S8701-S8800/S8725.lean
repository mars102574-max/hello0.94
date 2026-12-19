import Direct300.Schedule

namespace Direct300.S8725

def slice : Slice := ⟨29984400998, 29987683808, 101580632899, 101592276850, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205176 := by decide +kernel

def plan : Schedule 29984400998 29987683808 101580632899 101592276850 :=
  .leaf slice bounds.1

end Direct300.S8725
