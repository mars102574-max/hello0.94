import Direct300.Schedule

namespace Direct300.S7766

def slice : Slice := ⟨26828450180, 26831749453, 90414085420, 90425729370, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206205 := by decide +kernel

def plan : Schedule 26828450180 26831749453 90414085420 90425729370 :=
  .leaf slice bounds.1

end Direct300.S7766
