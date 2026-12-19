import Direct300.Schedule

namespace Direct300.S5785

def slice : Slice := ⟨20252835210, 20256176850, 67347421647, 67359065595, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208853 := by decide +kernel

def plan : Schedule 20252835210 20256176850 67347421647 67359065595 :=
  .leaf slice bounds.1

end Direct300.S5785
