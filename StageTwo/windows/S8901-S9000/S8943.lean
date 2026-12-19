import Direct300.Schedule

namespace Direct300.S8943

def slice : Slice := ⟨30699675449, 30702954790, 104119013869, 104130657819, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204959 := by decide +kernel

def plan : Schedule 30699675449 30702954790 104119013869 104130657819 :=
  .leaf slice bounds.1

end Direct300.S8943
