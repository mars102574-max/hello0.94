import Direct300.Schedule

namespace Direct300.S7972

def slice : Slice := ⟨27507717741, 27511013299, 92812738995, 92824382947, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205973 := by decide +kernel

def plan : Schedule 27507717741 27511013299 92812738995 92824382947 :=
  .leaf slice bounds.1

end Direct300.S7972
