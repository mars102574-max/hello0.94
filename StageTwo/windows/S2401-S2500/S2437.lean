import Direct300.Schedule

namespace Direct300.S2437

def slice : Slice := ⟨8879321452, 8882794169, 28361428952, 28373073961, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217045 := by decide +kernel

def plan : Schedule 8879321452 8882794169 28361428952 28373073961 :=
  .leaf slice bounds.1

end Direct300.S2437
