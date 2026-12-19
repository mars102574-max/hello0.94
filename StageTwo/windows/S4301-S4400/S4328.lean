import Direct300.Schedule

namespace Direct300.S4328

def slice : Slice := ⟨15354486950, 15357871696, 50382141782, 50393786789, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 211547 := by decide +kernel

def plan : Schedule 15354486950 15357871696 50382141782 50393786789 :=
  .leaf slice bounds.1

end Direct300.S4328
