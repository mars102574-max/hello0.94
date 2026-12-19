import Direct300.Schedule

namespace Direct300.S2942

def slice : Slice := ⟨10625398595, 10628841979, 34242158712, 34253803724, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 215212 := by decide +kernel

def plan : Schedule 10625398595 10628841979 34242158712 34253803724 :=
  .leaf slice bounds.1

end Direct300.S2942
