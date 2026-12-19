import Direct300.Schedule

namespace Direct300.S4672

def slice : Slice := ⟨16516767470, 16520140524, 54387705959, 54399349909, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210816 := by decide +kernel

def plan : Schedule 16516767470 16520140524 54387705959 54399349909 :=
  .leaf slice bounds.1

end Direct300.S4672
