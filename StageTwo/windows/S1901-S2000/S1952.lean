import Direct300.Schedule

namespace Direct300.S1952

def slice : Slice := ⟨7186843353, 7190351271, 22713599378, 22725244387, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 219245 := by decide +kernel

def plan : Schedule 7186843353 7190351271 22713599378 22725244387 :=
  .leaf slice bounds.1

end Direct300.S1952
