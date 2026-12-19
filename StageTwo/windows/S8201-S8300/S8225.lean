import Direct300.Schedule

namespace Direct300.S8225

def slice : Slice := ⟨28340933196, 28344224330, 95758658195, 95770302146, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205696 := by decide +kernel

def plan : Schedule 28340933196 28344224330 95758658195 95770302146 :=
  .leaf slice bounds.1

end Direct300.S8225
