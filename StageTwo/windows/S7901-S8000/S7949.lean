import Direct300.Schedule

namespace Direct300.S7949

def slice : Slice := ⟨27431915011, 27435210978, 92544928161, 92556572110, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205998 := by decide +kernel

def plan : Schedule 27431915011 27435210978 92544928161 92556572110 :=
  .leaf slice bounds.1

end Direct300.S7949
