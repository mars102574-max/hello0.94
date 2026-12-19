import Direct300.Schedule

namespace Direct300.S2941

def slice : Slice := ⟨10621955160, 10625398595, 34230513705, 34242158712, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 215215 := by decide +kernel

def plan : Schedule 10621955160 10625398595 34230513705 34242158712 :=
  .leaf slice bounds.1

end Direct300.S2941
