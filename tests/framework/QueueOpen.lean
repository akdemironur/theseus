import Theseus.Applications.QueueCallerA
import Theseus.Applications.QueueCallerB
import Theseus.Library.Queue.ClientA
import Theseus.Library.Queue.ClientB

open Theseus Library.Queue

example : type_of% (@ClientA.caller) := @Applications.Bounded.callerA
example : type_of% (@ClientB.caller) := @Applications.Bounded.callerB
