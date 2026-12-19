import Direct300.Schedule

namespace Direct300.S2005

def slice : Slice := ⟨7372651011, 7376154642, 23330784880, 23342429888, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 218977 := by decide +kernel

def plan : Schedule 7372651011 7376154642 23330784880 23342429888 :=
  .leaf slice bounds.1

end Direct300.S2005
