import Direct300.Schedule

namespace Direct300.S8384

def slice : Slice := ⟨28864008994, 28867297423, 97610046151, 97621690103, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205527 := by decide +kernel

def plan : Schedule 28864008994 28867297423 97610046151 97621690103 :=
  .leaf slice bounds.1

end Direct300.S8384
