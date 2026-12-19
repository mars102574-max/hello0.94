import Direct300.Schedule

namespace Direct300.S4285

def slice : Slice := ⟨15208910077, 15212296315, 49881406377, 49893051384, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 211640 := by decide +kernel

def plan : Schedule 15208910077 15212296315 49881406377 49893051384 :=
  .leaf slice bounds.1

end Direct300.S4285
