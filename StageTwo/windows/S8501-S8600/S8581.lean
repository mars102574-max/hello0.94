import Direct300.Schedule

namespace Direct300.S8581

def slice : Slice := ⟨29511507036, 29514792189, 99903904184, 99915548134, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205323 := by decide +kernel

def plan : Schedule 29511507036 29514792189 99903904184 99915548134 :=
  .leaf slice bounds.1

end Direct300.S8581
