import Direct300.Schedule

namespace Direct300.S7938

def slice : Slice := ⟨27395658197, 27398954360, 92416844718, 92428488667, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206011 := by decide +kernel

def plan : Schedule 27395658197 27398954360 92416844718 92428488667 :=
  .leaf slice bounds.1

end Direct300.S7938
