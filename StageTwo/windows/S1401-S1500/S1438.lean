import Direct300.Schedule

namespace Direct300.S1438

def slice : Slice := ⟨5371699168, 5375256723, 16728064534, 16739709543, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 222348 := by decide +kernel

def plan : Schedule 5371699168 5375256723 16728064534 16739709543 :=
  .leaf slice bounds.1

end Direct300.S1438
