import Direct300.Schedule

namespace Direct300.S8420

def slice : Slice := ⟨28982381827, 28985669650, 98029228331, 98040872278, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205489 := by decide +kernel

def plan : Schedule 28982381827 28985669650 98029228331 98040872278 :=
  .leaf slice bounds.1

end Direct300.S8420
