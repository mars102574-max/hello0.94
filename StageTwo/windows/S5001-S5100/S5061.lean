import Direct300.Schedule

namespace Direct300.S5061

def slice : Slice := ⟨17826558152, 17829919381, 58917202275, 58928846225, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210077 := by decide +kernel

def plan : Schedule 17826558152 17829919381 58917202275 58928846225 :=
  .leaf slice bounds.1

end Direct300.S5061
