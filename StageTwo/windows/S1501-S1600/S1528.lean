import Direct300.Schedule

namespace Direct300.S1528

def slice : Slice := ⟨5691430530, 5694978115, 17776115384, 17787760391, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 221725 := by decide +kernel

def plan : Schedule 5691430530 5694978115 17776115384 17787760391 :=
  .leaf slice bounds.1

end Direct300.S1528
