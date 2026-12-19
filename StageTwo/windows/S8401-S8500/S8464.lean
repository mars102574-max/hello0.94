import Direct300.Schedule

namespace Direct300.S8464

def slice : Slice := ⟨29127030243, 29130317331, 98541562104, 98553206053, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205443 := by decide +kernel

def plan : Schedule 29127030243 29130317331 98541562104 98553206053 :=
  .leaf slice bounds.1

end Direct300.S8464
