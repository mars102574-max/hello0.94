import Direct300.Schedule

namespace Direct300.S8041

def slice : Slice := ⟨27735069600, 27738363936, 93616171505, 93627815455, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205896 := by decide +kernel

def plan : Schedule 27735069600 27738363936 93616171505 93627815455 :=
  .leaf slice bounds.1

end Direct300.S8041
