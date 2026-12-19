import Direct300.Schedule

namespace Direct300.S1197

def slice : Slice := ⟨4510764892, 4514352909, 13921617260, 13933262270, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 224252 := by decide +kernel

def plan : Schedule 4510764892 4514352909 13921617260 13933262270 :=
  .leaf slice bounds.1

end Direct300.S1197
