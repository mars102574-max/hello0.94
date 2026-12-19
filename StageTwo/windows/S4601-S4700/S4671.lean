import Direct300.Schedule

namespace Direct300.S4671

def slice : Slice := ⟨16513394384, 16516767470, 54376062008, 54387705959, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210818 := by decide +kernel

def plan : Schedule 16513394384 16516767470 54376062008 54387705959 :=
  .leaf slice bounds.1

end Direct300.S4671
