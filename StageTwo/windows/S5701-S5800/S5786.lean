import Direct300.Schedule

namespace Direct300.S5786

def slice : Slice := ⟨20256176850, 20259518465, 67359065595, 67370709545, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208851 := by decide +kernel

def plan : Schedule 20256176850 20259518465 67359065595 67370709545 :=
  .leaf slice bounds.1

end Direct300.S5786
