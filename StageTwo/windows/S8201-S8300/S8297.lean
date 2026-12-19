import Direct300.Schedule

namespace Direct300.S8297

def slice : Slice := ⟨28577851016, 28581140918, 96597022553, 96608666505, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205619 := by decide +kernel

def plan : Schedule 28577851016 28581140918 96597022553 96608666505 :=
  .leaf slice bounds.1

end Direct300.S8297
