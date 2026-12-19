import Direct300.Schedule

namespace Direct300.S8465

def slice : Slice := ⟨29130317331, 29133604403, 98553206053, 98564850004, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205442 := by decide +kernel

def plan : Schedule 29130317331 29133604403 98553206053 98564850004 :=
  .leaf slice bounds.1

end Direct300.S8465
