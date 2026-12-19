import Direct300.Schedule

namespace Direct300.S2896

def slice : Slice := ⟨10466945884, 10470391703, 33706488280, 33718133289, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215364 := by decide +kernel

def plan : Schedule 10466945884 10470391703 33706488280 33718133289 :=
  .leaf slice bounds.1

end Direct300.S2896
