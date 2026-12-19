import Direct300.Schedule

namespace Direct300.S7893

def slice : Slice := ⟨27247312318, 27250609288, 91892866994, 91904510945, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206061 := by decide +kernel

def plan : Schedule 27247312318 27250609288 91892866994 91904510945 :=
  .leaf slice bounds.1

end Direct300.S7893
