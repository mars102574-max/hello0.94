import Direct300.Schedule

namespace Direct300.S1391

def slice : Slice := ⟨5204363321, 5207926357, 16180749090, 16192394100, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 222690 := by decide +kernel

def plan : Schedule 5204363321 5207926357 16180749090 16192394100 :=
  .leaf slice bounds.1

end Direct300.S1391
