import Direct300.Schedule

namespace Direct300.S7915

def slice : Slice := ⟨27319841504, 27323138079, 92149033879, 92160677829, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206036 := by decide +kernel

def plan : Schedule 27319841504 27323138079 92149033879 92160677829 :=
  .leaf slice bounds.1

end Direct300.S7915
