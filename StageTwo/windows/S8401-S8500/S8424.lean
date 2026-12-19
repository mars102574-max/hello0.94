import Direct300.Schedule

namespace Direct300.S8424

def slice : Slice := ⟨28995533021, 28998820778, 98075804129, 98087448079, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205485 := by decide +kernel

def plan : Schedule 28995533021 28998820778 98075804129 98087448079 :=
  .leaf slice bounds.1

end Direct300.S8424
