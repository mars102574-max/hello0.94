import Direct300.Schedule

namespace Direct300.S7144

def slice : Slice := ⟨24772650304, 24775961480, 83171548890, 83183192837, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206949 := by decide +kernel

def plan : Schedule 24772650304 24775961480 83171548890 83183192837 :=
  .leaf slice bounds.1

end Direct300.S7144
