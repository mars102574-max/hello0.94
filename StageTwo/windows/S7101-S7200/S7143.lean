import Direct300.Schedule

namespace Direct300.S7143

def slice : Slice := ⟨24769339107, 24772650304, 83159904939, 83171548890, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206950 := by decide +kernel

def plan : Schedule 24769339107 24772650304 83159904939 83171548890 :=
  .leaf slice bounds.1

end Direct300.S7143
