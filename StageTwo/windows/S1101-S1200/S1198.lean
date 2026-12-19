import Direct300.Schedule

namespace Direct300.S1198

def slice : Slice := ⟨4514352909, 4517940786, 13933262270, 13944907278, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 224243 := by decide +kernel

def plan : Schedule 4514352909 4517940786 13933262270 13944907278 :=
  .leaf slice bounds.1

end Direct300.S1198
