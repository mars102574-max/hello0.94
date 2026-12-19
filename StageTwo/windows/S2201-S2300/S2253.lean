import Direct300.Schedule

namespace Direct300.S2253

def slice : Slice := ⟨8239213168, 8242698259, 26218747218, 26230392228, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 217819 := by decide +kernel

def plan : Schedule 8239213168 8242698259 26218747218 26230392228 :=
  .leaf slice bounds.1

end Direct300.S2253
