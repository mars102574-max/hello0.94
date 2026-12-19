import Direct300.Schedule

namespace Direct300.S2730

def slice : Slice := ⟨9894183586, 9897638560, 31773416716, 31785061725, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215936 := by decide +kernel

def plan : Schedule 9894183586 9897638560 31773416716 31785061725 :=
  .leaf slice bounds.1

end Direct300.S2730
