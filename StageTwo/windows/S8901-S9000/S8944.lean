import Direct300.Schedule

namespace Direct300.S8944

def slice : Slice := ⟨30702954790, 30706234115, 104130657819, 104142301768, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204958 := by decide +kernel

def plan : Schedule 30702954790 30706234115 104130657819 104142301768 :=
  .leaf slice bounds.1

end Direct300.S8944
