import Direct300.Schedule

namespace Direct300.S1304

def slice : Slice := ⟨4893913893, 4897487628, 15167633271, 15179278280, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 223359 := by decide +kernel

def plan : Schedule 4893913893 4897487628 15167633271 15179278280 :=
  .leaf slice bounds.1

end Direct300.S1304
