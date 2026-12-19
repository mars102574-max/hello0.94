import Direct300.Schedule

namespace Direct300.S2811

def slice : Slice := ⟨10173853894, 10177304328, 32716662477, 32728307488, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215653 := by decide +kernel

def plan : Schedule 10173853894 10177304328 32716662477 32728307488 :=
  .leaf slice bounds.1

end Direct300.S2811
