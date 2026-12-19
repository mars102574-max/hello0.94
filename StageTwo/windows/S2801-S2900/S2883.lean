import Direct300.Schedule

namespace Direct300.S2883

def slice : Slice := ⟨10422145365, 10425591880, 33555103157, 33566748166, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215408 := by decide +kernel

def plan : Schedule 10422145365 10425591880 33555103157 33566748166 :=
  .leaf slice bounds.1

end Direct300.S2883
