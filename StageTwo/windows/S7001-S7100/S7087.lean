import Direct300.Schedule

namespace Direct300.S7087

def slice : Slice := ⟨24583880042, 24587192365, 82507843774, 82519487723, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207021 := by decide +kernel

def plan : Schedule 24583880042 24587192365 82507843774 82519487723 :=
  .leaf slice bounds.1

end Direct300.S7087
